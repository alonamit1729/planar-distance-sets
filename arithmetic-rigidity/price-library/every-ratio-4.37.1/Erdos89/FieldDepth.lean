module

public import Erdos89.CorrGroup

@[expose] public section

noncomputable section
open Finset Real
open scoped Classical Pointwise

namespace Erdos89.Symmetry
open Spatial

set_option linter.unusedSectionVars false

variable {F : Type*} [Field F] [DecidableEq F] {A D : Finset F} {x y s : F} {m n : ℕ}

/-- Count off-diagonal coincidences when every image is small. -/
theorem collision_lower {α β : Type*} [DecidableEq α] [DecidableEq β] (U : Finset α) (w : α → β) (N : ℝ)
    (h : ((U.image w).card:ℝ) ≤ N) :
    (U.card:ℝ)^2 ≤ N * ((U.card:ℝ) +
      ((U ×ˢ U).filter (fun p => p.1 ≠ p.2 ∧ w p.1 = w p.2)).card) := by
  let C := fun b => ((U.filter fun a => w a = b).card:ℝ)
  have hs (f : α → ℝ) := sum_fiberwise_of_maps_to (s:=U) (t:=U.image w)
    (g:=w) (fun a ha => mem_image_of_mem w ha) f
  have ht : ∑ b ∈ U.image w, C b = (U.card:ℝ) := by
    simpa [C] using hs (fun _ => 1)
  have hh : (∑ b ∈ U.image w, C b ^ 2) =
      (((U ×ˢ U).filter (fun p => w p.1 = w p.2)).card:ℝ) := by
    have he := hs (fun a => C (w a))
    have he' : (∑ b ∈ U.image w, C b ^ 2) = ∑ a ∈ U, C (w a) := by
      rw [← he]
      refine sum_congr rfl fun b _ => ?_
      rw [sq,show C b * C b = ((U.filter fun a => w a = b).card:ℝ) * C b from rfl,
        ← nsmul_eq_mul,← sum_const]
      exact sum_congr rfl fun a ha => by rw [(mem_filter.mp ha).2]
    rw [he',← sum_boole, sum_product]
    simp [C,eq_comm]
  have he : (((U ×ˢ U).filter (fun p => w p.1 = w p.2)).card:ℝ) ≤
      (U.card:ℝ) + ((U ×ˢ U).filter (fun p => p.1 ≠ p.2 ∧ w p.1 = w p.2)).card := by
    rw [← Nat.cast_add]
    apply Nat.cast_le.mpr
    rw [← diag_card U]
    refine (card_le_card ?_).trans (card_union_le _ _)
    intro p hp
    obtain ⟨h₁,h₂⟩ := mem_filter.mp hp
    by_cases h : p.1 = p.2
    · exact mem_union_left _ (mem_diag.mpr ⟨(mem_product.mp h₁).1,h⟩)
    · exact mem_union_right _ (mem_filter.mpr ⟨h₁,h,h₂⟩)
  have hc := sum_mul_sq_le_sq_mul_sq (U.image w) (fun _ => (1:ℝ)) C
  simp only [one_mul,one_pow,sum_const,nsmul_eq_mul,mul_one,ht,hh] at hc
  exact hc.trans (mul_le_mul h he (Nat.cast_nonneg _) (le_trans (Nat.cast_nonneg _) h))

def mix (s : F) (p : F × F) := p.1 + s * p.2

lemma mix_unique {x y : F × F} {s t : F} (hxy : x ≠ y)
    (hs : mix s x = mix s y) (ht : mix t x = mix t y) : s = t := by
  unfold mix at *
  have ha : x.2 ≠ y.2 := fun e => hxy (Prod.ext (by rw [e] at hs; exact add_right_cancel hs) e)
  exact mul_right_cancel₀ (sub_ne_zero.mpr ha) (by linear_combination hs - ht)

theorem mix_bound {N : ℝ} (hu : 0 < (A.card:ℝ))
    (hn : N * 2 < (A.card:ℝ)^2) (hn' : 0 ≤ N)
    (h : ∀ s ∈ D, (((A ×ˢ A).image (mix s)).card:ℝ) ≤ N) :
    (D.card:ℝ) < N * 2 ∨ D = ∅ := by
  by_cases hd : D = ∅
  · exact Or.inr hd
  left
  have hd' : 0 < (D.card:ℝ) := by exact_mod_cast card_pos.mpr (nonempty_iff_ne_empty.mpr hd)
  let U := A ×ˢ A
  let bad := fun s (p : (F × F) × F × F) => p.1 ≠ p.2 ∧ mix s p.1 = mix s p.2
  have hh : ∑ s ∈ D, (((U ×ˢ U).filter (bad s)).card:ℝ) ≤ (U.card:ℝ)^2 := by
    simp_rw [← sum_boole]
    rw [sum_comm]
    rw [sq,← Nat.cast_mul,← card_product,← mul_one (((U ×ˢ U).card):ℝ),← nsmul_eq_mul,← sum_const]
    refine sum_le_sum fun p _ => ?_
    rw [sum_boole,Nat.cast_le_one,card_le_one]
    intro s hs t ht
    exact mix_unique (mem_filter.mp hs).2.1 (mem_filter.mp hs).2.2 (mem_filter.mp ht).2.2
  have he : D.card * (U.card:ℝ)^2 ≤ N * (D.card * (U.card:ℝ) + (U.card:ℝ)^2) := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (add_le_add le_rfl hh) hn')
    rw [← nsmul_eq_mul,← nsmul_eq_mul,← sum_const,← sum_const,← sum_add_distrib,mul_sum]
    exact sum_le_sum (fun s hs => collision_lower U (mix s) N (h s hs))
  have hm : (U.card:ℝ) = (A.card:ℝ)^2 := by simp [U,sq]
  rw [← hm] at hn
  have hv : 0 < (U.card:ℝ) := hm.symm ▸ by positivity
  apply lt_of_mul_lt_mul_right _ (sq_nonneg (U.card:ℝ))
  linarith only [he,mul_lt_mul_of_pos_left hn (mul_pos hd' hv)]

end Erdos89.Symmetry

end

noncomputable section
open Finset Real
open scoped Classical Pointwise

namespace Erdos89.Symmetry
open Spatial

set_option linter.unusedSectionVars false

variable {R S : Type*} [CommRing R] [CommRing S] [DecidableEq R] [DecidableEq S]
    {A : Finset R} {x y : R} {m n : ℕ}

/-- Values of expressions of bounded depth with the prescribed leaves. -/
def pool (A : Finset R) : ℕ → Finset R
  | 0 => A
  | n + 1 =>
    let B := pool A n
    B ∪ (-B ∪ ((B+B) ∪ (B*B)))

lemma pool_succ (A : Finset R) (n : ℕ) : pool A n ⊆ pool A (n+1) := by
  rw [pool]
  exact subset_union_left

lemma pool_mono (h : m ≤ n) : pool A m ⊆ pool A n :=
  by
    induction h with
    | refl => exact Subset.rfl
    | step _ ih => exact ih.trans (pool_succ _ _)

lemma pool_mem (hx : x ∈ A) (n : ℕ) : x ∈ pool A n :=
  pool_mono (Nat.zero_le n) (show x ∈ pool A 0 from hx)

lemma pool_neg (hx : x ∈ pool A n) : -x ∈ pool A (n+1) :=
  mem_union_right _ (mem_union_left _ (neg_mem_neg hx))

lemma pool_add (hx : x ∈ pool A n) (hy : y ∈ pool A n) : x+y ∈ pool A (n+1) :=
  mem_union_right _ (mem_union_right _ (mem_union_left _ (add_mem_add hx hy)))

lemma pool_mul (hx : x ∈ pool A n) (hy : y ∈ pool A n) : x*y ∈ pool A (n+1) :=
  mem_union_right _ (mem_union_right _ (mem_union_right _ (mul_mem_mul hx hy)))

lemma pool_sub (hx : x ∈ pool A n) (hy : y ∈ pool A n) : x-y ∈ pool A (n+2) := by
  rw [sub_eq_add_neg]
  exact pool_add (pool_succ A n hx) (pool_neg hy)

lemma pool_pool (A : Finset R) (m n : ℕ) : pool (pool A m) n = pool A (m+n) := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [Nat.add_succ,pool.eq_2,ih]

lemma pool_image (A : Finset R) (f : R →+* S) (n : ℕ) :
    (pool A n).image f = pool (A.image f) n := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [pool.eq_2,image_union,image_neg,image_add,image_mul,ih]

lemma pool_subring (D : Set R) (h : ∀ a ∈ A, a ∈ D)
    (ha : ∀ x ∈ D, ∀ y ∈ D, x+y ∈ D) (hm : ∀ x ∈ D, ∀ y ∈ D, x*y ∈ D)
    (hn : ∀ x ∈ D, -x ∈ D) (n : ℕ) : ∀ x ∈ pool A n, x ∈ D := by
  induction n with
  | zero => exact h
  | succ n ih =>
    intro x hx
    simp only [pool.eq_2,mem_union] at hx
    rcases hx with h | h | h | h
    · exact ih _ h
    · obtain ⟨y,hy,rfl⟩ := mem_neg.mp h
      exact hn _ (ih _ hy)
    · obtain ⟨x,hx,y,hy,rfl⟩ := mem_add.mp h
      exact ha _ (ih _ hx) _ (ih _ hy)
    · obtain ⟨x,hx,y,hy,rfl⟩ := mem_mul.mp h
      exact hm _ (ih _ hx) _ (ih _ hy)

end Erdos89.Symmetry

end

noncomputable section
open Finset Real
open scoped Classical Pointwise

namespace Erdos89.Symmetry
open Spatial

set_option linter.unusedSectionVars false

variable {F : Type*} [Field F] [DecidableEq F] {A D : Finset F} {x y s : F} {m n : ℕ}

def Quotients (A : Finset F) (s : F) : Prop :=
  ∃ a ∈ A, ∃ b ∈ A, ∃ c ∈ A, ∃ d ∈ A, c ≠ d ∧ s = (a-b)/(c-d)

def rep (A : Finset F) (n : ℕ) (s : F) : Prop :=
  ∃ u ∈ pool A n, ∃ v ∈ pool A n, v ≠ 0 ∧ s = u/v

lemma Quotients.rep2 (h : Quotients A s) : rep A 2 s := by
  obtain ⟨a,ha,b,hb,c,hc,d,hd,he,rfl⟩ := h
  exact ⟨_,pool_sub (pool_mem ha 0) (pool_mem hb 0),_,
    pool_sub (pool_mem hc 0) (pool_mem hd 0),sub_ne_zero.mpr he,rfl⟩

lemma rep.up (h : rep A m s) (h' : m ≤ n) : rep A n s := by
  obtain ⟨u,hu,v,hv,he,rfl⟩ := h
  exact ⟨_,pool_mono h' hu,_,pool_mono h' hv,he,rfl⟩

lemma rep.add (hx : rep A n x) (hy : rep A n y) : rep A (n+2) (x+y) := by
  obtain ⟨u,hu,v,hv,he,rfl⟩ := hx
  obtain ⟨a,ha,b,hb,hb',rfl⟩ := hy
  exact ⟨_,pool_add (pool_mul hu hb) (pool_mul ha hv),_,pool_succ _ _ (pool_mul hv hb),
    mul_ne_zero he hb',by field_simp⟩

lemma rep.mul (hx : rep A n x) (hy : rep A n y) : rep A (n+1) (x*y) := by
  obtain ⟨u,hu,v,hv,he,rfl⟩ := hx
  obtain ⟨a,ha,b,hb,hb',rfl⟩ := hy
  exact ⟨_,pool_mul hu ha,_,pool_mul hv hb,mul_ne_zero he hb',div_mul_div_comm _ _ _ _⟩

lemma rep.mix_card (h : rep A n s) :
    ((A ×ˢ A).image (mix s)).card ≤ (pool A (n+2)).card := by
  obtain ⟨u,hu,v,hv,he,rfl⟩ := h
  refine card_le_card_of_injOn (fun x => v*x) ?_ (mul_right_injective₀ he).injOn
  intro x hx
  obtain ⟨⟨a,b⟩,h,rfl⟩ := mem_image.mp hx
  obtain ⟨ha,hb⟩ := mem_product.mp h
  change v * (a + u / v * b) ∈ _
  rw [mul_add,← mul_assoc,mul_div_cancel₀ _ he]
  exact pool_add (pool_mul hv (pool_mem ha n)) (pool_mul hu (pool_mem hb n))

lemma quotients_of_small (h : ((A ×ˢ A).image (mix s)).card < A.card ^ 2) : Quotients A s := by
  by_contra hn
  have hi : Set.InjOn (mix s) ↑(A ×ˢ A) := by
    rintro ⟨a,b⟩ hp ⟨c,d⟩ hq h
    obtain ⟨ha,hb⟩ := mem_product.mp hp
    obtain ⟨hc,hd⟩ := mem_product.mp hq
    change a + s*b = c + s*d at h
    by_cases he : b = d
    · rw [he] at h
      exact Prod.ext (add_right_cancel h) he
    · exact False.elim (hn ⟨c,hc,a,ha,b,hb,d,hd,he,
        (eq_div_iff (sub_ne_zero.mpr he)).mpr (by linear_combination h)⟩)
  rw [card_image_of_injOn hi,card_product,sq] at h
  exact lt_irrefl _ h

lemma quotients_field (h₀ : 0 ∈ A) (h₁ : 1 ∈ A)
    (h : (pool A 6).card < A.card ^ 2) :
    ∃ E : Subfield F, ∀ x, x ∈ E ↔ Quotients A x := by
  have grow : ∀ x, rep A 4 x → Quotients A x := fun _ hx =>
    quotients_of_small (lt_of_le_of_lt hx.mix_card h)
  have ha : ∀ x ∈ A, Quotients A x := fun x hx =>
    ⟨x,hx,0,h₀,1,h₁,0,h₀,one_ne_zero,by simp⟩
  refine ⟨{ carrier := {x | Quotients A x}
            zero_mem' := ha _ h₀
            one_mem' := ha _ h₁
            add_mem' := fun hx hy => grow _ ((Quotients.rep2 hx).add (Quotients.rep2 hy))
            mul_mem' := fun hx hy => grow _ (((Quotients.rep2 hx).mul (Quotients.rep2 hy)).up
              (by decide))
            neg_mem' := ?_
            inv_mem' := ?_ },fun _ => Iff.rfl⟩
  · rintro _ ⟨a,ha,b,hb,c,hc,d,hd,he,rfl⟩
    exact ⟨b,hb,a,ha,c,hc,d,hd,he,by rw [← neg_div,neg_sub]⟩
  · rintro _ ⟨a,hax,b,hb,c,hc,d,hd,he,rfl⟩
    by_cases h' : a = b
    · simpa only [Set.mem_ofPred_eq,h',sub_self,zero_div,inv_zero] using ha 0 h₀
    · exact ⟨c,hc,d,hd,a,hax,b,hb,h',inv_div _ _⟩

end Erdos89.Symmetry

end

noncomputable section
open Finset Real
open scoped Classical Pointwise

namespace Erdos89.Symmetry
open Spatial

set_option linter.unusedSectionVars false

variable {F : Type*} [Field F] [DecidableEq F] {A D : Finset F} {x y s : F} {m n : ℕ}

variable [Fintype F]

lemma pool_in_field (E : Subfield F) (h : ∀ x ∈ A, x ∈ E) (n : ℕ) : ∀ x ∈ pool A n, x ∈ E :=
  pool_subring (E : Set F) h (fun _ hx _ hy => E.add_mem hx hy)
    (fun _ hx _ hy => E.mul_mem hx hy) (fun _ hx => E.neg_mem hx) n

lemma pool_grow (h₀ : 0 ∈ A) (h₁ : 1 ∈ A) (h : (pool A 6).card * 2 < A.card ^ 2) :
    ∃ E : Subfield F, ∀ x, x ∈ E ↔ x ∈ pool A 8 := by
  obtain ⟨E,he⟩ := quotients_field h₀ h₁ (by omega)
  have ha : ∀ x ∈ A, x ∈ E := fun x hx => (he x).mpr
    ⟨x,hx,0,h₀,1,h₁,0,h₀,one_ne_zero,by simp⟩
  let D := univ.filter (fun x => x ∈ E)
  have hd (x : F) : x ∈ D ↔ x ∈ E := by simp [D]
  have hh : (D.card:ℝ) < (pool A 6).card * 2 := by
    have hv : 0 < (A.card:ℝ) := Nat.cast_pos.mpr (card_pos.mpr ⟨_,h₀⟩)
    refine (mix_bound hv (by exact_mod_cast h) (Nat.cast_nonneg (pool A 6).card)
      (D:=D) ?_).resolve_right (nonempty_iff_ne_empty.mp ⟨0,(hd _).mpr (E.zero_mem)⟩)
    intro s hs
    exact Nat.cast_le.mpr ((((he s).mp ((hd _).mp hs)).rep2.up
      (by decide : 2 ≤ 4)).mix_card)
  have ht : D.card < (pool A 6).card * 2 := by exact_mod_cast hh
  refine ⟨E,fun x => ⟨fun hx => ?_,fun h' => pool_in_field E ha _ _ h'⟩⟩
  let B := pool A 6
  let U := B.image (fun y => x+y)
  have hb : ∀ y ∈ B, y ∈ E := pool_in_field E ha 6
  have hm : B ∪ U ⊆ D := by
    intro y hy
    apply (hd y).mpr
    rcases mem_union.mp hy with hy | hy
    · exact hb _ hy
    · obtain ⟨z,hz,rfl⟩ := mem_image.mp hy
      exact E.add_mem hx (hb _ hz)
  have hd' : ¬Disjoint B U := by
    intro h'
    have h'₁ := card_le_card hm
    rw [card_union_of_disjoint h',show U.card = B.card from
      card_image_of_injOn (add_right_injective x).injOn] at h'₁
    rw [mul_two] at ht
    exact (not_le.mpr ht) h'₁
  obtain ⟨y,hy,hy'⟩ := not_disjoint_iff.mp hd'
  obtain ⟨z,hz,rfl⟩ := mem_image.mp hy'
  simpa using pool_sub (show x+z ∈ pool A 6 from hy) (show z ∈ pool A 6 from hz)

theorem field_depth {T : ℝ} (ht : 10 ≤ T) (h₀ : 0 ∈ A) (h₁ : 1 ∈ A)
    (ha : T^2 < (A.card:ℝ)) (n : ℕ) (hu : ((pool A (8*n)).card:ℝ) ≤ T^(n+1)) :
    ∃ E : Subfield F, ∀ x, x ∈ E ↔ x ∈ pool A (8*n) := by
  by_contra hn
  have ht' : 0 < T := by linarith
  have h (k : ℕ) (hk : k ≤ n) : T^(k+1) < ((pool A (8*k)).card:ℝ) := by
    induction k with
    | zero => simpa [pool] using (show T < (A.card:ℝ) by nlinarith)
    | succ k ih =>
      let B := pool A (8*k)
      have hsize : T^2 < (B.card:ℝ) := ha.trans_le
        (Nat.cast_le.mpr (card_le_card fun x hx => pool_mem hx _))
      have hg : B.card ^ 2 ≤ (pool B 6).card * 2 := by
        by_contra! he
        obtain ⟨E,he'⟩ := pool_grow (pool_mem h₀ (8*k)) (pool_mem h₁ (8*k)) he
        apply hn
        refine ⟨E,fun x => ⟨fun hx => ?_,fun hx => ?_⟩⟩
        · have hx' := (he' x).mp hx
          rw [pool_pool] at hx'
          exact pool_mono (by omega : 8*k+8 ≤ 8*n) hx'
        · exact pool_in_field E (fun y hy => (he' y).mpr (pool_mem
            (pool_mem hy (8*k)) 8)) _ _ hx
      have hg' : (B.card:ℝ)^2 ≤ (pool B 6).card * 2 := by exact_mod_cast hg
      rw [pow_succ T (k+1)]
      calc
        _ < (B.card:ℝ) * T := mul_lt_mul_of_pos_right (ih (by omega)) ht'
        _ ≤ (B.card:ℝ) ^ 2 / 2 := by
          have : 2*T ≤ (B.card:ℝ) := by nlinarith
          nlinarith
        _ ≤ ((pool B 6).card:ℝ) := by linarith
        _ ≤ _ := by
          unfold B
          rw [pool_pool]
          exact Nat.cast_le.mpr (card_le_card (pool_mono (by omega)))
  exact (not_lt.mpr hu) (h n le_rfl)

end Erdos89.Symmetry

end
