module

public import Erdos89.ContrastCount

@[expose] public section

noncomputable section
open Finset Real
open scoped Classical Pointwise

namespace Erdos89.Symmetry
open Spatial

set_option linter.unusedSectionVars false

variable {m n l b e d : ℕ} {A P r T L Z : ℝ}

def Ready (m : ℕ) (A P r : ℝ) :=
  ∃ n l T L Z, Costs m n l P T L Z (A^4) L r ∧ A ≤ Z ∧
    Z^13 ≤ L ∧ amp Z m ≤ L ∧ (10:ℝ)^(2*m) ≤ L ∧ L^18 ≤ P ∧
    T^5 < P ∧ T^(82+2*m) ≤ P^((1:ℝ)/100)

lemma make_ready
    (ha : 10 ≤ A) (hm : (m:ℝ) ≤ A) (hd : (10:ℝ)^(2*m) ≤ A) (hr : 0 < r)
    (hT : T^d = P) (hL : L^e = T) (hZ : Z = (A^4)^(6^(l+1))) (hl₁ : 0 < L)
    (h₁ : Z^(14*(m+1)) ≤ L) (h₂ : 96*(total n m+1) ≤ e)
    (h₃ : r*L^11 < L^l) (h₄ : r^2 * L^10 ≤ T^n)
    (h₅ : 100*(82+2*m) ≤ d) : Ready m A P r := by
  have ha' : 1 ≤ A := by linarith
  have hk : 10 ≤ A^4 := ten_pow ha (by decide)
  have hz : A ≤ Z := by
    rw [hZ]
    exact (le_self_pow₀ ha' (by decide : 4 ≠ 0)).trans
      (le_self_pow₀ (by linarith) (by positivity))
  have hz' : 1 ≤ Z := ha'.trans hz
  have h₁' : Z^13 ≤ L :=
    (pow_le_pow_right₀ hz' (by omega : 13 ≤ 14*(m+1))).trans h₁
  have hzl : Z ≤ L := (le_self_pow₀ hz' (by decide)).trans h₁'
  have hal := hz.trans hzl
  have hl : 1 ≤ L := ha'.trans hal
  have ht : L^2 ≤ T := by rw [← hL]; exact pow_le_pow_right₀ hl (by omega)
  have hlt : L ≤ T := (le_self_pow₀ hl (by decide)).trans ht
  have ht' := hl.trans hlt
  have ht'' : 1 < T := by linarith
  have h₆ : T^9 ≤ P := by rw [← hT]; exact pow_le_pow_right₀ ht' (by omega)
  refine ⟨n,l,T,L,Z,⟨hk,hm.trans hz,hr,hl₁.le,hZ.symm.le,hzl,le_rfl,ht,?_,h₆,h₃,?_,h₄⟩,
    hz,h₁',?_,hd.trans hal,?_,?_,?_⟩
  · have hh : (2:ℝ)^m ≤ L := by
      refine le_trans ?_ (hd.trans hal)
      exact (pow_le_pow_left₀ (by norm_num) (by norm_num : (2:ℝ) ≤ 10) m).trans
        (pow_le_pow_right₀ (by norm_num) (by omega))
    exact (mul_le_mul_of_nonneg_left hh hl₁.le).trans (by rwa [← sq])
  · rw [← pow_mul,← hL]
    exact pow_le_pow_right₀ hl h₂
  · unfold amp
    rw [← pow_mul,← pow_succ']
    exact (pow_le_pow_right₀ hz' (by omega)).trans h₁
  · rw [← hT,← hL,← pow_mul]
    exact pow_le_pow_right₀ hl (by nlinarith)
  · rw [← hT]
    exact pow_lt_pow_right₀ ht'' (by omega)
  · rw [← hT,← rpow_natCast,← rpow_natCast,← rpow_mul (by linarith : 0 ≤ T)]
    apply rpow_le_rpow_of_exponent_le ht'
    norm_num
    have hh : 100 * (82 + 2*(m:ℝ)) ≤ d := by exact_mod_cast h₅
    linarith

end Erdos89.Symmetry

end

noncomputable section
open Finset Real
open scoped Classical Pointwise

namespace Erdos89.Symmetry
open Spatial

set_option linter.unusedSectionVars false

variable {m n l b e d : ℕ} {A P r T L Z : ℝ}

theorem ready_exponent (m b : ℕ) :
    ∃ N : ℕ, ∀ A P r : ℝ, 10 ≤ A → (m:ℝ) ≤ A → (10:ℝ)^(2*m) ≤ A →
      0 < P → A^N ≤ P → 0 < r → r ≤ P^b → Ready m A P r := by
  let d := 100*(82+2*m)
  let n := d*(b*2)+10
  let e := 96*(total n m+1)
  let l := e*(d*b)+12
  let j := 6^(l+1)
  let N := 4*j*(14*(m+1))*e*d
  refine ⟨N,fun A P r ha hm hd hp hN hr hr' => ?_⟩
  have hd' : d ≠ 0 := by unfold d; omega
  have he' : e ≠ 0 := by unfold e; omega
  let T := P^((d:ℝ)⁻¹)
  let L := T^((e:ℝ)⁻¹)
  let Z := (A^4)^j
  have ht : 0 < T := rpow_pos_of_pos hp _
  have hl : 0 < L := rpow_pos_of_pos ht _
  have hT : T^d = P := rpow_inv_natCast_pow hp.le hd'
  have hL : L^e = T := rpow_inv_natCast_pow ht.le he'
  have ha' : 1 < A := by linarith
  have hz : Z^(14*(m+1)) ≤ L := by
    apply (pow_le_pow_iff_left₀ (by unfold Z; positivity) hl.le he').mp
    apply (pow_le_pow_iff_left₀ (by unfold Z; positivity) (by positivity) hd').mp
    rw [hL,hT]
    unfold Z
    simp only [← pow_mul]
    exact hN
  have hz' : 1 < L := lt_of_lt_of_le
    (one_lt_pow₀ (one_lt_pow₀ (one_lt_pow₀ ha' (by decide : 4 ≠ 0))
      (by unfold j; positivity)) (by positivity)) hz
  have hlt : L ≤ T := (le_self_pow₀ hz'.le he').trans hL.le
  have h₂ : r ≤ T^(d*b) := hr'.trans (by rw [← hT,pow_mul T d b])
  refine make_ready (n:=n) (l:=l) ha hm hd hr hT hL rfl hl hz le_rfl ?_ ?_ le_rfl
  · have h₃ : r ≤ L^(e*(d*b)) := h₂.trans (by rw [pow_mul L e (d*b),hL])
    refine (mul_le_mul_of_nonneg_right h₃ (by positivity : 0 ≤ L^11)).trans_lt ?_
    rw [← pow_add]
    exact pow_lt_pow_right₀ hz' (by unfold l; omega)
  · unfold n
    rw [pow_add,← mul_assoc d b 2,pow_mul T (d*b)]
    exact mul_le_mul (pow_le_pow_left₀ hr.le h₂ _) (pow_le_pow_left₀ hl.le hlt _)
      (by positivity) (by positivity)

def Adequate (b : ℕ) (A P : ℝ) :=
  ∀ m ≤ b, ∀ r, 0 < r → r ≤ P^b → Ready m A P r

theorem adequate_exponent (b : ℕ) :
    ∃ N : ℕ, ∀ A P : ℝ, 10 ≤ A → (b:ℝ) ≤ A → (10:ℝ)^(2*b) ≤ A →
      0 < P → A^N ≤ P → Adequate b A P := by
  choose k hk using fun m => ready_exponent m b
  refine ⟨(range (b+1)).sup k,fun A P ha hb hd hp he m hm r hr hr' =>
    hk m A P r ha ((Nat.cast_le.mpr hm).trans hb)
      ((pow_le_pow_right₀ (by norm_num) (by omega)).trans hd) hp ?_ hr hr'⟩
  exact (pow_le_pow_right₀ (by linarith) (le_sup (f:=k) (mem_range.mpr (by omega)))).trans he

end Erdos89.Symmetry

end

noncomputable section
open Finset Real
open scoped Classical Pointwise

namespace Erdos89.Symmetry
open Spatial

set_option linter.unusedSectionVars false

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {F : ι → Type*}
    [∀ i, Field (F i)] [∀ i, DecidableEq (F i)] [∀ i, Fintype (F i)]
    {B H S : Finset (Moves F)} {g h z : Moves F} {s t x y : Space F}
    {i j : ι} {r T L K M : ℝ} {m n k : ℕ}

variable {D : Finset (Space F)} {a b f : Space F → ℝ} {W Z : ℝ}

variable {I J : Finset ι} {V : ∀ i, Finset (F i)} {c : Space F} {X Y : Finset (Space F)}

variable {P A C : ℝ} {D₀ : Finset (F i)} {R : Finset (Finset (F i))}

variable {d : ℝ}

lemma ready_large (h : Ready m A P r) : A ≤ P := by
  obtain ⟨n,l,T,L,Z,u,hz,_⟩ := h
  exact hz.trans (u.small.trans (u.lt.trans ((le_self_pow₀ (by linarith [u.top])
    (by decide)).trans u.thin)))

lemma initial_loss (ha : 10 ≤ A) : A^2 + 1 ≤ A^4 := by
  nlinarith [show 2 ≤ A^2 by nlinarith,show A^4 = (A^2)^2 by ring]

lemma first_corr (ha : 10 ≤ A) (hr : 0 < r) : 2*(r/A^4) ≤ r/A := by
  have h : 0 < A := by linarith
  field_simp
  nlinarith [show A^2 ≤ A^3 from pow_le_pow_right₀ (by linarith) (by decide)]

/-- A quantitative version of the distinct-characteristic affine symmetry bound.
The primes need only be bounded from below. The sign convention uses source a
and target b. In Contrast, the index set records the coordinates forgotten. -/
theorem affine_count (u : Ready (Fintype.card ι) A P r) (ha : 10 ≤ A)
    (hp : ∀ i, P ≤ (ringChar (F i):ℝ)) (hchar : Function.Injective (fun i => ringChar (F i)))
    (hx : Caps a r P A) (hx' : ∀ x, 0 ≤ a x) (hy : Caps b r P A) (hy' : ∀ x, 0 ≤ b x)
    (hd : 2*(5:ℝ)^Fintype.card ι ≤ d) (hd' : d ≤ A)
    (hS : ∀ g ∈ S, r/A ≤ corr b a g ∧ Contrast d a b g) :
    (S.card:ℝ) ≤ r*P^((1:ℝ)/100) := by
  obtain ⟨n,l,T,L,Z,w,hZ,hL,hA,hm,hP,hT,he⟩ := u
  have ht : 0 < T := by linarith [w.top]
  have hv : 0 < P := lt_trans (by positivity) hT
  have h₀ : 0 ≤ A := by linarith
  have v : Filtering a r P A Z L := ⟨w.pos,hv,w.z_floor,hx,hx',h₀,hZ,w.dim,hL,hA,hm,
    fun i => hP.trans (hp _)⟩
  refine le_trans ?_ (mul_le_mul_of_nonneg_left he w.pos.le)
  refine w.contrast_count v hy' ((hy.energy h₀).trans (mul_le_mul_of_nonneg_left
    ((le_add_of_nonneg_right zero_le_one).trans (initial_loss ha)) w.pos.le))
    (initial_loss ha) hd (hd'.trans (hZ.trans w.small)) ?_ ?_ hchar
  · intro g hg
    exact ⟨(first_corr ha w.pos).trans (hS _ hg).1,(hS _ hg).2⟩
  · intro i
    exact lt_of_le_of_lt (pow_le_pow_right₀ (by linarith [w.top]) (by decide : 4 ≤ 5))
      (hT.trans_le (hp _))

/-- The two digits at a single place. Reciprocal slopes replace distinct
characteristics and no hypothesis on proper correlations is needed. -/
theorem reciprocal_count {E : Type*} [Field E] [Fintype E] [DecidableEq E]
    {f b : Space (Twin E) → ℝ} {S : Finset (Moves (Twin E))}
    (u : Ready 2 A P r) (ha : 10 ≤ A) (hp : P ≤ (ringChar E:ℝ)) (hr : r ≤ ringChar E*A)
    (hx : Caps f r P A) (hy : Caps b r P A) (hs : ∀ i, SliceBound f i A)
    (hS : ∀ g ∈ S, r/A ≤ corr b f g ∧ Reciprocal g) :
    (S.card:ℝ) ≤ r*P^((1:ℝ)/100) := by
  obtain ⟨n,l,T,L,Z,w,hZ,_,_,_,_,hT,he⟩ := u
  have ht : 0 < T := by linarith [w.top]
  have hv := prime_pos E
  have h₀ : 0 ≤ A := by linarith
  have ha' := hZ.trans (w.small.trans w.lt)
  have h₁ : A^2 ≤ A^4 := (le_add_of_nonneg_right zero_le_one).trans (initial_loss ha)
  have h₂ : T^4 < (ringChar E:ℝ) :=
    lt_of_le_of_lt (pow_le_pow_right₀ (by linarith [w.top]) (by decide : 4 ≤ 5)) (hT.trans_le hp)
  have h₃ : T^3 * (r*T) < (ringChar E:ℝ)^2 := by
    calc
      _ ≤ T^3*(ringChar E*T*T) := by gcongr; exact hr.trans (mul_le_mul_of_nonneg_left ha' hv.le)
      _ = T^5*(ringChar E:ℝ) := by ring
      _ < _ := by rw [sq]; exact mul_lt_mul_of_pos_right (hT.trans_le hp) hv
  refine le_trans ?_ (mul_le_mul_of_nonneg_left he w.pos.le)
  have he' := mul_le_mul_of_nonneg_left h₁ w.pos.le
  exact w.twin_count (hx.up w.pos (lt_trans (by positivity) hT) (hZ.trans w.small)) ((hx.energy h₀).trans he') ((hy.energy h₀).trans he')
    (fun g hg => (div_le_div_of_nonneg_left w.pos.le (by linarith : 0 < A)
      (le_self_pow₀ (by linarith) (by decide))).trans (hS _ hg).1)
    (fun _ hg => (hS _ hg).2) h₂ h₃ (fun i x => (hs i x).trans ha')

end Erdos89.Symmetry

end
