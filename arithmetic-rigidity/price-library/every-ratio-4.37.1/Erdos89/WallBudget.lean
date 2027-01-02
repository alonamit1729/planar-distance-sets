module

public import Erdos89.JetTransfer

@[expose] public section

noncomputable section
open Finset Polynomial
open scoped Classical

namespace Erdos89.Wall

def common (p : V → U) (t : ℝ) : Prop := (∀ w, (p w).eval t = 0) → ∀ w, p w = 0

theorem common_outside (p : V → U) (n : ℕ) (h : ∀ w, (p w).natDegree ≤ n) :
    ∃ S : Finset ℝ, S.card ≤ n ∧ ∀ t ∉ S, common p t := by
  by_cases h0 : ∀ w, p w = 0
  · exact ⟨∅, by simp,fun _ _ _ => h0⟩
  push Not at h0
  obtain ⟨w,hw⟩ := h0
  exact ⟨(p w).roots.toFinset, (Multiset.toFinset_card_le ..).trans
    ((card_roots' ..).trans (h w)),fun _ ht hz => (ht (Multiset.mem_toFinset.mpr
    ((mem_roots hw).mpr (hz w)))).elim⟩

structure Sheet where
  f : Poly
  e : V

namespace Sheet

variable (s : Sheet) (l : Ray)

def flat (w : V) := wronskian (l.normal s.f s.e) (l.normal s.f w)
def check (w : V) := obs (l.normal s.f s.e) (l.normal s.f w)

structure Clear (t : ℝ) : Prop where
  t₁ : common (s.flat l) t
  t₂ : common (s.check l) t
  t₃ : common (l.contact s.f s.e) t

theorem filter_out : ∃ S : Finset ℝ, S.card ≤ 18*s.f.totalDegree+1 ∧ ∀ t ∉ S, s.Clear l t := by
  obtain ⟨A,hA,a⟩ := common_outside (s.flat l) (2*s.f.totalDegree)
    (fun w => (w_degree ..).trans (by
      have := l.normal_degree s.f w; have := l.normal_degree s.f s.e; omega))
  obtain ⟨B,hB,b⟩ := common_outside (s.check l) (8*s.f.totalDegree+1)
    (fun _ => obs_degree (l.normal_degree ..) (l.normal_degree ..))
  obtain ⟨C,hC,c⟩ := common_outside (l.contact s.f s.e) (8*s.f.totalDegree) (l.contact_degree s.f s.e)
  refine ⟨A ∪ B ∪ C,(card_union_le ..).trans ?_,fun t ht => ?_⟩
  · have := card_union_le A B
    omega
  · simp only [notMem_union] at ht
    exact ⟨a t ht.1.1,b t ht.1.2,c t ht.2⟩

structure Good (x : V) : Prop where
  onRay : l.On x
  contained : l.line s.f = 0
  nz : N s.f x s.e ≠ 0
  clean : s.Clear l (x 0)

end Sheet

end Erdos89.Wall

end

noncomputable section
open Finset MvPolynomial
open scoped Classical

namespace Erdos89.Wall

structure Gate (P : Poly) where
  atPt : V → Sheet
  atLine : Ray → Sheet
  out : Ray → Finset ℝ
  loss (l : Ray) : (out l).card ≤ 19*P.totalDegree + 1
  good {l : Ray} {x : V} : eval x P = 0 → l.On x → x 0 ∉ out l →
    atPt x = atLine l ∧ (atLine l).Good l x

theorem basic_gate (P : Poly) (hp : P ≠ 0) (hd : P.totalDegree = 0) :
    Nonempty (Gate P) := by
  let s : Sheet := ⟨0,0⟩
  refine ⟨fun _ => s,fun _ => s,fun _ => ∅,by simp,?_⟩
  intro l x he
  exfalso
  apply hp
  rw [totalDegree_eq_zero_iff_eq_C.mp hd] at he ⊢
  rw [eval_C] at he
  rw [he,map_zero]

theorem next_gate (P : Poly) (e : V) (g : Gate (D e P))
    (h : (D e P).totalDegree < P.totalDegree) : Nonempty (Gate P) := by
  let s : Sheet := ⟨P,e⟩
  choose E hE he using s.filter_out
  let out (l : Ray) : Finset ℝ :=
    if l.line P ≠ 0 then (l.line P).roots.toFinset
    else if l.line (D e P) ≠ 0 then (l.line (D e P)).roots.toFinset ∪ E l
    else g.out l
  refine ⟨fun x => if eval x (D e P) ≠ 0 then s else g.atPt x,
    fun l => if l.line (D e P) ≠ 0 then s else g.atLine l,out,?_,?_⟩
  · intro l
    dsimp only [out]
    split
    · exact (Multiset.toFinset_card_le _).trans ((Polynomial.card_roots' _).trans
        ((l.deg _).trans (by omega)))
    split
    · have ha := hE l
      change (E l).card ≤ 18*P.totalDegree+1 at ha
      have hb := ((Polynomial.card_roots' _).trans (l.deg (D e P)))
      have hc := (Multiset.toFinset_card_le _).trans hb
      exact (card_union_le ..).trans (by omega)
    · exact (g.loss l).trans (by omega)
  · intro l x hx hl ho
    change l.atT (x 0) = x at hl
    dsimp only [out] at ho
    by_cases hp : l.line P ≠ 0
    · rw [if_pos hp] at ho
      exact (ho (Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hp).mpr
        ((l.ev _ _).trans (by rw [hl,hx]))))).elim
    rw [if_neg hp] at ho
    by_cases hu : l.line (D e P) ≠ 0
    · rw [if_pos hu,notMem_union] at ho
      have hv : eval x (D e P) ≠ 0 := fun h0 => ho.1 (Multiset.mem_toFinset.mpr
        ((Polynomial.mem_roots hu).mpr ((l.ev _ _).trans (by rw [hl,h0]))))
      rw [if_pos hu,if_pos hv]
      exact ⟨rfl, hl,not_not.mp hp,hv,he _ _ ho.2⟩
    · rw [if_neg hu] at ho
      have hv : eval x (D e P) = 0 := by
        rw [← hl,← l.ev,not_not.mp hu,Polynomial.eval_zero]
      rw [if_neg hu, if_neg (not_ne_iff.mpr hv)]
      exact g.good hv hl ho

theorem gate_exists (P : Poly) (hp : P ≠ 0) : Nonempty (Gate P) := by
  by_cases h : P.totalDegree = 0
  · exact basic_gate P hp h
  obtain ⟨i,hi⟩ := some_partial h
  let e : V := Pi.single i 1
  have eD : D e P = pderiv i P := by simp [D,e,Pi.single_apply]
  have hd : (D e P).totalDegree < P.totalDegree := by
    rw [eD]
    exact (partial_degree ..).trans_lt (by omega)
  exact next_gate P e (Classical.choice (gate_exists (D e P) (eD.symm ▸ hi))) hd
termination_by P.totalDegree

end Erdos89.Wall

end

noncomputable section
open Finset MvPolynomial
open scoped Classical

namespace Erdos89.Wall

def Span (l m k : Ray) : Prop := ∃ a b : ℝ, a • l.v + b • m.v = k.v

variable {P : Poly} (g : Gate P)

namespace Gate

def Rigid (l : Ray) : Prop := ∀ w, (g.atLine l).flat l w = 0

structure Hit (l : Ray) (x : V) : Prop where
  wall : eval x P = 0
  onRay : l.On x
  ok : x 0 ∉ g.out l

structure Join (l m : Ray) (x : V) : Prop where
  left : g.Hit l x
  right : g.Hit m x
  ne : l ≠ m

variable {g} {l m k : Ray} {x y : V}

theorem Hit.good (h : g.Hit l x) : (g.atLine l).Good l x :=
  (g.good h.wall h.onRay h.ok).2

theorem Hit.same (h : g.Hit l x) (i : g.Hit m x) : g.atLine l = g.atLine m :=
  (g.good h.wall h.onRay h.ok).1.symm.trans (g.good i.wall i.onRay i.ok).1

theorem Join.cross (p : g.Join l m x) : Cross l m (g.atLine l).f x := by
  refine ⟨p.left.onRay,p.right.onRay,p.ne,p.left.good.contained,?_⟩
  rw [p.left.same p.right]
  exact p.right.good.contained

theorem Hit.null (h : g.Hit l x) (i : g.Hit m x) :
    ((l.normal (g.atLine l).f m.v).eval (x 0)) = 0 := by
  rw [Ray.normal,Ray.ev,h.onRay,h.same i,← i.onRay,← m.ev,← m.deriv,i.good.contained,
    map_zero,Polynomial.eval_zero]

theorem Join.pencil (p : g.Join l m x) (hk : g.Hit k x) : Span l m k := by
  apply p.cross.tangent p.left.good.nz
  have := p.left.null hk
  rwa [Ray.normal,Ray.ev,p.left.onRay] at this

theorem Join.fixed (p : g.Join l m x) (r : g.Rigid l) (q : g.Join l k y) : Span l m k := by
  have h (z : V) (hz : g.Hit l z) :
      (l.normal (g.atLine l).f (g.atLine l).e).eval (z 0) ≠ 0 := by
    rw [Ray.normal,Ray.ev,hz.onRay]
    exact hz.good.nz
  have hne : l.normal (g.atLine l).f (g.atLine l).e ≠ 0 := by
    intro e
    exact h x p.left (by rw [e,Polynomial.eval_zero])
  obtain ⟨a,ha⟩ := prop_of_wron hne (r k.v)
  have ht := q.left.null q.right
  rw [ha,Polynomial.eval_mul,Polynomial.eval_C] at ht
  have hz := (mul_eq_zero.mp ht).resolve_right (h y q.left)
  apply p.cross.tangent p.left.good.nz
  have hu : (l.normal (g.atLine l).f k.v).eval (x 0) = 0 := by
    rw [ha,hz,map_zero,zero_mul,Polynomial.eval_zero]
  rwa [Ray.normal,Ray.ev,p.left.onRay] at hu

theorem Join.transverse (p : g.Join l m x) (r : ¬g.Rigid l) :
    II (g.atLine l).f x l.v m.v ≠ 0 := fun e =>
  r (p.left.good.clean.t₁ (p.cross.nonflat p.left.good.nz e))

theorem Join.one (p : g.Join l m x) (r : ¬g.Rigid l) (q : g.Join l k y)
    (h : Span l k m) : x = y := by
  have hs := p.left.same p.right
  have hc := p.right.good.clean
  rw [← hs] at hc
  have he := p.left.good.nz
  have hd := p.transverse r
  have hv := p.left.good.clean.t₂ (p.cross.transfer_all he hd
    (hc.t₃ (p.cross.swap.van_contact he) l.v)) m.v
  have hne : l.normal (g.atLine l).f m.v ≠ 0 := by
    intro hz
    apply hd
    have a := congrArg (fun t : U => (Polynomial.derivative t).eval (x 0)) hz
    rw [Ray.normal,Ray.deriv,Ray.ev,p.left.onRay,map_zero,Polynomial.eval_zero] at a
    exact a
  have hu (z : V) (hz : g.Hit l z) :
      (l.normal (g.atLine l).f (g.atLine l).e).eval (z 0) ≠ 0 := by
    rw [Ray.normal,Ray.ev,hz.onRay]
    exact hz.good.nz
  have ht : (l.normal (g.atLine l).f m.v).eval (y 0) = 0 := by
    obtain ⟨a,b,h⟩ := h
    have h₁ := q.left.null q.left
    have h₂ := q.left.null q.right
    rw [← h,Ray.normal,add_D,scale_D,scale_D,map_add,map_mul,map_mul,Ray.line_C,Ray.line_C,
      Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_mul]
    unfold Ray.normal at h₁ h₂
    rw [h₁,h₂,mul_zero,mul_zero,zero_add]
  have heq := single_of_obs hne hv (hu x p.left) (hu y q.left) (p.left.null p.right) ht
  exact p.left.onRay.symm.trans ((congrArg l.atT heq).trans q.left.onRay)

end Gate

end Erdos89.Wall

end

noncomputable section
open Finset MvPolynomial
open scoped Classical

namespace Erdos89.Wall

variable {α β γ δ : Type*} {S T : Finset α} {n b B R : ℕ} {L : Finset Ray}

/-- Each fiber on S has at most B elements. -/
def AtMost (S : Finset α) (f : α → β) (B : ℕ) : Prop :=
  ∀ T ⊆ S, (∀ r ∈ T, ∀ s ∈ T, f r = f s) → T.card ≤ B

namespace AtMost

variable {f : α → β} {u : α → γ}

theorem mk [DecidableEq β] (h : ∀ r ∈ S, (S.filter fun s => f s = f r).card ≤ B) : AtMost S f B := by
  intro T hT e
  rcases T.eq_empty_or_nonempty with ht|⟨r,hr⟩
  · simp [ht]
  exact (card_le_card (fun s hs => mem_filter.mpr ⟨hT hs,e s hs r hr⟩)).trans (h r (hT hr))

theorem mono (h : AtMost S f B) (hT : T ⊆ S) : AtMost T f B :=
  fun t ht => h t (ht.trans hT)

theorem refine (h : AtMost S f B) (hu : ∀ r ∈ T, ∀ s ∈ T, u r = u s → f r = f s)
    (hT : T ⊆ S) : AtMost T u B :=
  fun t ht e => h t (ht.trans hT) fun r hr s hs => hu r (ht hr) s (ht hs) (e r hr s hs)

theorem charge (h : AtMost S f B) {A : Finset β} (ha : ∀ r ∈ S, f r ∈ A) : S.card ≤ B*A.card :=
  card_le_mul_card_image_of_maps_to ha _ fun _ _ => h _ (filter_subset ..) fun _ hr _ hs =>
    (mem_filter.mp hr).2.trans (mem_filter.mp hs).2.symm

theorem price [DecidableEq β] (h : AtMost S f B) (hT : S ⊆ T) : S.card ≤ B*(T.image f).card :=
  h.charge fun _ hr => mem_image_of_mem _ (hT hr)

end AtMost

structure Flags (α γ : Type*) where
  a : α → Ray
  b : α → Ray
  x : α → V
  key : α → γ

namespace Flags

variable (F : Flags α γ)

def first (r : α) := (F.x r,F.a r)
def second (r : α) := (F.x r,F.b r)
def rent (r : α) := (F.key r,F.a r)
def flag (r : α) := (F.x r,F.key r,F.a r)

def family (L : Finset Ray) (x : V) := L.filter (fun l => l.On x)

structure Valid (S : Finset α) (L : Finset Ray) (B : ℕ) : Prop where
  left : ∀ r ∈ S, F.a r ∈ L
  right : ∀ r ∈ S, F.b r ∈ L
  hit : ∀ r ∈ S, (F.a r).On (F.x r)
  hit' : ∀ r ∈ S, (F.b r).On (F.x r)
  ne : ∀ r ∈ S, F.a r ≠ F.b r
  inj : ∀ r ∈ S, ∀ s ∈ S, F.a r = F.a s → F.b r = F.b s → r = s
  plane : ∀ r ∈ S, ∀ s ∈ S, F.a r = F.a s →
    (F.key r = F.key s ↔ Span (F.a r) (F.b r) (F.b s))
  cap : AtMost S F.flag B

variable {F}

theorem Valid.restrict (h : F.Valid S L B) (ht : T ⊆ S) {M : Finset Ray}
    (ha : ∀ r ∈ T, F.a r ∈ M) (hb : ∀ r ∈ T, F.b r ∈ M) : F.Valid T M B :=
  ⟨ha,hb,fun r hr => h.hit r (ht hr),fun r hr => h.hit' r (ht hr),
    fun r hr => h.ne r (ht hr),fun r hr s hs => h.inj r (ht hr) s (ht hs),
    fun r hr s hs => h.plane r (ht hr) s (ht hs),h.cap.mono ht⟩

theorem Valid.mono (h : F.Valid S L B) (ht : T ⊆ S) : F.Valid T L B :=
  h.restrict ht (fun r hr => h.left r (ht hr)) (fun r hr => h.right r (ht hr))

theorem Valid.price [DecidableEq β] (h : F.Valid S L B) {f : α → β} (ht : T ⊆ S)
    (he : ∀ r ∈ T, ∀ s ∈ T, f r = f s → F.x r = F.x s ∧ F.key r = F.key s ∧ F.a r = F.a s) :
    T.card ≤ B*(S.image f).card := by
  apply AtMost.price _ ht
  apply h.cap.refine _ ht
  intro r hr s hs h
  obtain ⟨hx,hk,ha⟩ := he r hr s hs h
  exact Prod.ext hx (Prod.ext hk ha)

end Flags

end Erdos89.Wall

end

noncomputable section
open Finset MvPolynomial
open scoped Classical

namespace Erdos89.Wall

variable {α β γ δ : Type*} {S T : Finset α} {n b B R : ℕ} {L : Finset Ray}

namespace Flags

variable {F : Flags α γ} {P : Poly} {g : Gate P}

theorem bad_count (g : Gate P) (l : α → Ray) (x : α → V)
    (ha : ∀ r ∈ S, l r ∈ L) (ho : ∀ r ∈ S, (l r).On (x r))
    (hb : AtMost S (fun r => (x r,l r)) b)
    (hT : T ⊆ S) (h : ∀ r ∈ T, x r 0 ∈ g.out (l r)) :
    T.card ≤ b*((19*P.totalDegree + 1)*L.card) := by
  have ht : AtMost T (fun r => (l r,x r 0)) b := by
    apply hb.refine _ hT
    intro r hr s hs he
    obtain ⟨he,ht⟩ := Prod.mk.inj he
    refine Prod.ext ?_ he
    have e := ho r (hT hr)
    unfold Ray.On at e
    rw [he,ht] at e
    exact e.symm.trans (ho s (hT hs))
  have hh : AtMost (T.image (fun r => (l r,x r 0))) Prod.fst (19*P.totalDegree+1) := by
    apply AtMost.mk
    rintro ⟨u,t⟩ _
    apply le_trans _ (g.loss u)
    apply card_le_card_of_injOn Prod.snd
    · intro p hp
      obtain ⟨hp,hu⟩ := mem_filter.mp hp
      obtain ⟨r,hr,rfl⟩ := mem_image.mp hp
      change l r = u at hu
      rw [← hu]
      exact h r hr
    · exact fun a ha c hc he => Prod.ext ((mem_filter.mp ha).2.trans
        (mem_filter.mp hc).2.symm) he
  exact (ht.price Subset.rfl).trans (Nat.mul_le_mul_left _ (hh.charge fun p hp => by
    obtain ⟨r,hr,rfl⟩ := mem_image.mp hp
    exact ha r (hT hr)))

theorem Valid.primal (h : F.Valid S L B) (ht : T ⊆ S)
    (hi : ∀ r ∈ T, g.Join (F.a r) (F.b r) (F.x r)) :
    T.card ≤ B*(S.image F.first).card := by
  apply h.price ht
  intro r hr s hs he
  obtain ⟨hx,ha⟩ := Prod.mk.inj he
  refine ⟨hx, (h.plane r (ht hr) s (ht hs) ha).mpr ((hi r hr).pencil ?_),ha⟩
  rw [hx]
  exact (hi s hs).right

theorem Valid.dual (h : F.Valid S L B) (ht : T ⊆ S)
    (hi : ∀ r ∈ T, g.Join (F.a r) (F.b r) (F.x r))
    (hc : AtMost S F.rent R) :
    T.card ≤ R*L.card + B*(S.image F.rent).card := by
  let A := T.filter fun r => g.Rigid (F.a r)
  let D := T.filter fun r => ¬g.Rigid (F.a r)
  rw [← card_filter_add_card_filter_not (s := T) (fun r => g.Rigid (F.a r))]
  apply Nat.add_le_add
  · have hf : AtMost A F.a R := by
      apply hc.refine _ ((filter_subset ..).trans ht)
      intro r hr s hs he
      obtain ⟨hr,hh⟩ := mem_filter.mp hr
      have hs' := (mem_filter.mp hs).1
      refine Prod.ext ((h.plane r (ht hr) s (ht hs') he).mpr ?_) he
      apply (hi r hr).fixed hh (y := F.x s)
      rw [he]
      exact hi s hs'
    exact hf.charge fun r hr => h.left _ (ht (mem_filter.mp hr).1)
  · apply h.price ((filter_subset ..).trans ht)
    intro r hr s hs he
    obtain ⟨hr,hh⟩ := mem_filter.mp hr
    have hs' := (mem_filter.mp hs).1
    obtain ⟨hk,ha⟩ := Prod.mk.inj he
    refine ⟨(hi r hr).one hh (k := F.b s) ?_ ?_,hk,ha⟩
    · rw [ha]
      exact hi s hs'
    · rw [ha]
      exact (h.plane s (ht hs') r (ht hr) ha.symm).mp hk.symm

end Flags

end Erdos89.Wall

end

noncomputable section
open Finset MvPolynomial
open scoped Classical

namespace Erdos89.Wall

variable {α β γ δ : Type*} {S T : Finset α} {n b B R : ℕ} {L : Finset Ray}

namespace Flags

variable {F : Flags α γ} {P : Poly} {g : Gate P}

theorem Valid.wall (h : F.Valid S L B) (hp : P ≠ 0)
    (hb : AtMost S F.first b) (hb' : AtMost S F.second b)
    (payment : ∀ g : Gate P, ∀ T ⊆ S, (∀ r ∈ T, g.Join (F.a r) (F.b r) (F.x r)) → T.card ≤ n) :
    (S.filter fun r => eval (F.x r) P = 0).card ≤
      2*b*((19*P.totalDegree+1)*L.card) + n := by
  obtain ⟨g⟩ := gate_exists P hp
  let A := S.filter fun r => F.x r 0 ∈ g.out (F.a r)
  let D := S.filter fun r => F.x r 0 ∈ g.out (F.b r)
  let E := S.filter fun r => g.Join (F.a r) (F.b r) (F.x r)
  have ha : A.card ≤ b*((19*P.totalDegree+1)*L.card) :=
    bad_count g F.a F.x h.left h.hit hb (filter_subset ..) fun _ hr => (mem_filter.mp hr).2
  have hd : D.card ≤ b*((19*P.totalDegree+1)*L.card) :=
    bad_count g F.b F.x h.right h.hit' hb' (filter_subset ..) fun _ hr => (mem_filter.mp hr).2
  have he : E.card ≤ n := payment _ _ (filter_subset ..) fun _ hr => (mem_filter.mp hr).2
  have hs : S.filter (fun r => eval (F.x r) P = 0) ⊆ A ∪ D ∪ E := by
    intro r hr
    obtain ⟨hr,hz⟩ := mem_filter.mp hr
    simp only [mem_union,A,D,E,mem_filter,hr,true_and]
    by_cases a : F.x r 0 ∈ g.out (F.a r)
    · exact .inl (.inl a)
    by_cases d : F.x r 0 ∈ g.out (F.b r)
    · exact .inl (.inr d)
    exact .inr ⟨⟨hz,h.hit r hr,a⟩,⟨hz,h.hit' r hr,d⟩,h.ne r hr⟩
  apply (card_le_card hs).trans
  apply (card_union_le ..).trans
  have := card_union_le A D
  rw [mul_assoc 2 b, two_mul]
  omega

theorem Valid.ranged (h : F.Valid S L B)
    (hb : ∀ r ∈ S, (family L (F.x r)).card ≤ b) :
    AtMost S F.first b ∧ AtMost S F.second b := by
  constructor
  · apply AtMost.mk
    intro r hr
    apply le_trans _ (hb r hr)
    apply card_le_card_of_injOn F.b
    · intro s hs
      obtain ⟨hs,he⟩ := mem_filter.mp hs
      exact mem_filter.mpr ⟨h.right s hs,(Prod.mk.inj he).1 ▸ h.hit' s hs⟩
    intro s hs t ht he
    exact h.inj _ (mem_filter.mp hs).1 _ (mem_filter.mp ht).1
      (Prod.mk.inj ((mem_filter.mp hs).2.trans (mem_filter.mp ht).2.symm)).2 he
  · apply AtMost.mk
    intro r hr
    apply le_trans _ (hb r hr)
    apply card_le_card_of_injOn F.a
    · intro s hs
      obtain ⟨hs,he⟩ := mem_filter.mp hs
      exact mem_filter.mpr ⟨h.left s hs,(Prod.mk.inj he).1 ▸ h.hit s hs⟩
    intro s hs t ht he
    exact h.inj _ (mem_filter.mp hs).1 _ (mem_filter.mp ht).1 he
      (Prod.mk.inj ((mem_filter.mp hs).2.trans (mem_filter.mp ht).2.symm)).2

theorem Valid.per_point (h : F.Valid S L B)
    (hb : ∀ r ∈ S, (family L (F.x r)).card ≤ b) : AtMost S F.x (b^2) := by
  apply AtMost.mk
  intro r hr
  apply le_trans _ (Nat.pow_le_pow_left (hb r hr) 2)
  rw [sq,← card_product]
  apply card_le_card_of_injOn (fun t => (F.a t,F.b t))
  · intro s hs
    obtain ⟨hs,e⟩ := mem_filter.mp hs
    rw [← e]
    exact mem_product.mpr ⟨mem_filter.mpr ⟨h.left _ hs,h.hit _ hs⟩,
      mem_filter.mpr ⟨h.right _ hs,h.hit' _ hs⟩⟩
  · intro s hs t ht he
    exact h.inj _ (mem_filter.mp hs).1 _ (mem_filter.mp ht).1
      (Prod.mk.inj he).1 (Prod.mk.inj he).2

end Flags

end Erdos89.Wall

end
